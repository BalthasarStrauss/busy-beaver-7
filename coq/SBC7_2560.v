(* SBC7_2560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2560_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_1RE0RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_1LE0LG_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2560_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_1RE1RG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_1LE1LG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2560_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LF_0LA1LE_0LG0RF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RF_0RA1RE_0RG0LF_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2560_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LF_0LA1LE_0LG0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RF_0RA1RE_0RG0LF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2560_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LF_0LA1LE_0LG0RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RF_0RA1RE_0RG0LF_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_2560_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LG_0LA1LE_1LF0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RG_0RA1RE_1RF0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2560_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1RG_0LA1LE_1RE0RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1LG_0RA1RE_1LE0LG_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LA_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LA_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LA_0RG1RB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LA_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LF---_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LD_1LE0LA_0RG1RB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LD_1LE0LA_0RG1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2560_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LD_1LE0LA_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
