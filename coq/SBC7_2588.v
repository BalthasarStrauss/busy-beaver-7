(* SBC7_2588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_00 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE0LD_1LB---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_01 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE0LD_1LB1RA_0RG---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_02 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE1LD_1LB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_03 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE1LG_1LB---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_04 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE1RG_1LB---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_05 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_0RE0LB_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_06 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_0RE0LD_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_07 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_0RE1LF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2588_08 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_0RE1RF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE0RA_0LA1LF_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE0LA_0RA1RF_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_10 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE0RA_0LA1LF_1LA---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE0LA_0RA1RF_1RA---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_11 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE0RA_0LA1LF_1LA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE0LA_0RA1RF_1RA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_12 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE0RA_0LA1LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE0LA_0RA1RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_13 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE0RA_0LA1LF_1LA---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE0LA_0RA1RF_1RA---_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2588_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RG_1LE1LB_0LA1LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LG_1RE1RB_0RA1RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
