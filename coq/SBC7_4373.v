(* SBC7_4373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_4373_00 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1RC_1LE0RA_0LA0LF_1LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1LC_1RE0LA_0RA0RF_1RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4373_01 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1RC_1LE0RA_1LA0LF_1LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1LC_1RE0LA_1RA0RF_1RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4373_02 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1RC_1LE0RA_1LA0LF_1LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1LC_1RE0LA_1RA0RF_1RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4373_03 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LB_1LE---_1RE0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4373_04 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LD_1LE---_0RC0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4373_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LD_1LE---_1RE0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_06 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA---_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_07 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA---_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_08 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LB_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LB_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_10 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LB_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LC_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LG_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_13 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA1LE_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4373_14 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_1RE0LA_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
