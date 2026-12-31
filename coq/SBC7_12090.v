(* SBC7_12090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_00 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RB1LD_1LE---_1RF0LB_1LF0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LB1RD_1RE---_1LF0RB_1RF0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RB1LD_1LE---_1RF0LB_1LF0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LB1RD_1RE---_1LF0RB_1RF0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RC1LD_1LE---_1RF0LB_1LF0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LC1RD_1RE---_1LF0RB_1RF0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12090_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RC1LD_1LE---_1RF0LB_1LF0RA_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LC1RD_1RE---_1LF0RB_1RF0LA_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_04 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RC1LD_1LE---_1RF0LB_1LF0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LC1RD_1RE---_1LF0RB_1RF0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_05 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RC1LD_1LE---_1RF0LB_1LF0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LC1RD_1RE---_1LF0RB_1RF0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12090_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RG1LD_1LE0LC_1RF1LG_---0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LG1RD_1RE0RC_1LF1RG_---0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12090_07 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LD1LC_0LE0LB_1RE1RA_1LF0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RD1RC_0RE0RB_1LE1LA_1RF0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12090_08 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RB---_1RF0LB_1LF0RA_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0LB---_1LF0RB_1RF0LA_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RB---_1RF0LB_1LF0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0LB---_1LF0RB_1RF0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RB---_1RF0LB_1LF0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0LB---_1LF0RB_1RF0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12090_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RB---_1RF1LG_1LC0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0LB---_1LF1RG_1RC0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12090_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RE_1LB1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LE_1RB1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE1LD_1LE---_1RF0LB_1LF0RA_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE1RD_1RE---_1LF0RB_1RF0LA_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12090_14 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE1LD_1LE---_1RF0LB_1LF0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE1RD_1RE---_1LF0RB_1RF0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
