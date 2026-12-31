(* SBC7_10606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10606_00 : ~halts (TM_from_str "1RB1RB_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10606_01 : ~halts (TM_from_str "1RB1RB_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10606_02 : ~halts (TM_from_str "1RB1RB_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10606_03 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_0LE1LC_1RA0RG_1RE1RF_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10606_04 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_0LE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10606_05 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_0RE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10606_06 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_1LE1LC_0RF1RC_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10606_07 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_1LE1LC_1RA0RG_1RE1RF_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10606_08 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0LD_1LE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10606_09 : ~halts (TM_from_str "1RB1RB_0LC---_1LF1LD_1RA0RE_1RF0LC_1RD0RG_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10606_10 : ~halts (TM_from_str "1RB1RB_0LC---_1LG0LD_1RE1LC_1RF0RF_1RA1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10606_11 : ~halts (TM_from_str "1RB1RB_0LC---_1RA0LD_1LE1LC_1RF1RE_1RG0LE_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10606_12 : ~halts (TM_from_str "1RB1RB_0LC---_1RA0LD_1LE1LC_1RF1RE_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10606_13 : ~halts (TM_from_str "1RB1RB_0LC---_1RC0LD_1LE1LC_1RF1RE_1RG0LE_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10606_14 : ~halts (TM_from_str "1RB1RB_0LC---_1RC0LD_1LE1LC_1RF1RE_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
