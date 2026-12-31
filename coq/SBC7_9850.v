(* SBC7_9850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RD_0LA---_0LA0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RD_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RE_0LA---_0LA0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RE_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RE_1RF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RF_0LA---_0LA0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RF_0LD---_0LA0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RF_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RF_1RF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9850_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RG_1RE---_1LE0LA_0LB0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LG_1LE---_1RE0RA_0RB0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9850_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RG_1RE---_1LE0LA_0LB0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LG_1LE---_1RE0RA_0RB0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9850_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RG_1RE---_1LE0LA_0LB0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LG_1LE---_1RE0RA_0RB0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9850_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1LA_1RE---_1LE0LA_0LB0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD1RA_1LE---_1RE0RA_0RB0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9850_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RB_1RE---_1LE0LA_0LB0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD1LB_1LE---_1RE0RA_0RB0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9850_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RD_1LC0RE_1LF0RB_0LA0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
