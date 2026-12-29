(* SBC7_4442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LD_1LA1LG_1RF0LB_0RB0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4442_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LD_1LE0LB_1RF0LG_0RB0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0RD_1LA0LB_1RF0LA_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0RD_1LA0LB_1RF0LB_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0RD_1LA0LB_1RF1RC_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LB_1LA0LB_1RF1RC_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4442_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LB_1LA0LB_1RF1RF_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4442_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LD_1LA0LB_1RF1RF_0RB0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_4442_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LA---_1RF0LG_0RB0RF_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4442_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LA0RA_1RF0LB_0RB1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4442_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LA0RA_1RF0LG_0RB1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4442_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LB0LA_0RF1RA_1RB0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1RB0RA_0LF1LA_1LB0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4442_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LB0LA_0RF1RA_1RB0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1RB0RA_0LF1LA_1LB0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4442_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LB0LA_0RF1RF_1RB0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1RB0RA_0LF1LF_1LB0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_4442_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1LB0LA_0RF1RF_1RB0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE0RD_1RB0RA_0LF1LF_1LB0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
