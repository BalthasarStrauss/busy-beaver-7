(* SBC7_3129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3129_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1RD_1LA0LG_0RB0RF_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1LD_1RA0RG_0LB0LF_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3129_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1RD_1LA0LG_0RB0RF_1RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1LD_1RA0RG_0LB0LF_1LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0RD_0RB1LA_1LA1RE_1RC1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0RD_0RB1LA_1LA1RE_1RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0RD_0RB1RB_1LA1RE_1RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3129_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0RD_0RB1RB_1LA1RE_1RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE1RD_0RC0LB_0LF1RG_1RB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RE1LD_0LC0RB_0RF1LG_1LB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE1RD_0RC0LB_0LF1RG_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RE1LD_0LC0RB_0RF1LG_1LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_3129_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LF1RD_0RE0RG_0RB1LF_1LA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3129_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LF1RD_1LC0LA_1LD---_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RF1LD_1RC0RA_1RD---_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3129_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA0LD_1LC0RE_0RG1LF_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA0RD_1RC0LE_0LG1RF_0RB0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3129_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_0RA1RG_1LA1LC_1RD---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3129_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0LG_1LD0RA_1LC0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1LD_1RA0RG_1RD0LA_1RC0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RG_1LA0LB_1RD---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3129_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RG_1LA0LB_1RD---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
