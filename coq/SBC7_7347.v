(* SBC7_7347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_00 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD1RE_1LE1RG_0LF0RC_1RC0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7347_01 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD0LC_1RB0LC_1RF0RE_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_02 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LE_0LC---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_03 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LE_0LE---_0RG1LF_1RG1LB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_04 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LE_0LE---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_05 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LE_1LA---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_06 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LE_1RE---_0RF1LG_1LB0RA_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7347_07 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LF_1LA---_1RA0RA_1LG0LF_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7347_08 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0LF_1LA---_1RA0RA_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_7347_09 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1RB_1LC0RF_1LD0LE_0RG1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7347_10 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LD0RE_0LA1LD_0LC1LA_1RG0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7347_11 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LC_1LE1RG_0LB0RA_0LD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7347_12 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LC_1LE1RG_0LB1RC_0LD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7347_13 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LF_1LE---_1LB0RA_0RE1LG_1RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_7347_14 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0LE_1RE1LA_1LA0LE_1RG1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0RE_1LE1RA_1RA0RE_1LG1LB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;0;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.
