(* SBC7_8274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8274_00 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RD0RB_1LE1LG_1LA0LF_0LA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LD0LB_1RE1RG_1RA0RF_0RA1LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_8274_01 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RE0RA_0LC0LG_0LF0LA_1LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LE0LA_0RC0RG_0RF0RA_1RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8274_02 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RF0RA_0LE0RB_1LF---_1RB0LG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8274_03 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LB0RA_0LE0LF_1LA0RA_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_1RB0LA_0RE0RF_1RA0LA_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8274_04 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RA0LB_0RF0LE_1RF0LA_0RG1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] [0;0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8274_05 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE0LD_0LB0RB_0LC0RF_0RA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_8274_06 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LE0RD_0RE0LB_1RF0LA_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8274_07 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LG0RA_0RE---_1RG0RF_0RB0LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8274_08 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LG0RB_0RE0LD_0RF0LF_1LC1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8274_09 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LC_0RE0LB_1RB1LF_0LG---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RC_0LE0RB_1LB1RF_0RG---_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8274_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LF1LA_0RE0LD_0RC0LC_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8274_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RA1RD_0RG0LE_1RF1LC_0RB---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8274_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_---0LD_1LA1LF_1RB0RE_0RE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_---0RD_1RA1RF_1LB0LE_0LE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8274_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA0RD_0LF1LE_0RB1LG_1RE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_0RA0LD_0RF1RE_0LB1RG_1LE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8274_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA1RD_1LA0RE_1RF0LB_0RB0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
