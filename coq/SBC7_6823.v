(* SBC7_6823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6823_00 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LG_0RE1LF_1LF1RC_0LC0RA_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6823_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_0LE0RE_1LF1LE_1RC0LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_0RE0LE_1RF1RE_1LC0RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6823_02 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LA_1LE0RE_0LA0LF_1LE1LD_1RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_03 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LF_0RE1LA_1RF1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_04 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LF_0RE1LC_1RF1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_05 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LF_0RE1LD_1RF1RC_0LC1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_06 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_1LE0LD_1RF1LD_0LB0RC_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_07 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_1LE0LD_1RF1LD_0LG0RC_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000 d1=111 d1a=111 *)
Lemma sbc7_6823_08 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_1LE0RD_0LF1LE_0LA1LE_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000 d1=111 d1a=111 *)
Lemma sbc7_6823_09 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_1RE0RD_0LF1LE_0LA1LE_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6823_10 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RG_1RE0LF_0LD1LE_1RA1LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6823_11 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD0RA_1RE0LF_1RF0RB_1LD0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6823_12 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD0RA_1RE0LF_1RF0RB_1LD1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6823_13 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RE_1LB0LD_0LF0RA_0LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LE_1RB0RD_0RF0LA_0RD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6823_14 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0LD_0RE0LD_1LF1RA_0LC---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
