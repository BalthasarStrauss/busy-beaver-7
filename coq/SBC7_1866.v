(* SBC7_1866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1866_00 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_0RE0RG_1LD0RF_0LB---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1866_01 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_0RE0RG_1LD1RF_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1866_02 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0RB_1RB1LB_0RB1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_1866_03 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG1LD_0RB---_1RF0LG_1LF1LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG1RD_0LB---_1LF0RG_1RF1RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1866_04 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RE1LD_1LB0RB_0RD0LF_0LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_1LE1RD_1RB0LB_0LD0RF_0RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1866_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1LC_0RE1RF_0LF---_1RA0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1866_06 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1LC_1RE1RF_1RB---_1RA0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1866_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1RC1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1866_08 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1RC1LB_0RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1866_09 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1RD_0RE0RG_0RF0LB_1LD---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1866_10 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LE0RD_1RC0RG_0LD1LA_---1LC_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RE0LD_1LC0LG_0RD1RA_---1RC_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1866_11 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RA1LD_0LE0RB_1LB0RD_0RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1866_12 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RA1LD_0LE0RB_1RD1LB_0RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1866_13 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1866_14 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE0RD_1LF1RC_0RG1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
