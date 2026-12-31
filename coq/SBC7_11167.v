(* SBC7_11167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11167_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1LA1LC_0RF0RA_1RB1RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11167_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1LA1LC_0RF0RA_1RB1RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11167_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1LA1LC_0RF0RA_1RB1RF_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11167_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1LA1LC_0RF0RA_1RB1RF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11167_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1LA1LC_0RF0RA_1RB1RF_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11167_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1LE0RC_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1RE0LC_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11167_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1LE1LE_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1RE1RE_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11167_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11167_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11167_09 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1RC1LE_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1LC1RE_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11167_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11167_11 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11167_12 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11167_13 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1LA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11167_14 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
