(* SBC7_263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0LG_0RF0LB_1LB0RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0RG_0LF0RB_1RB0LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_01 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0LG_0RF0LB_1LB0RB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0RG_0LF0RB_1RB0LB_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_263_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA0RB_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA0LB_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_263_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA0RE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA0LE_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_263_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA0RE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA0LE_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_263_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA1LF_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_06 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_07 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_08 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_09 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_12 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_263_13 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_263_14 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
