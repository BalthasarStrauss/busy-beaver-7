(* SBC7_12410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_00 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE1LF_0RC1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE1RF_0LC1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_01 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE1LF_1LB1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE1RF_1RB1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_02 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE1LF_1RD1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE1RF_1LD1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_12410_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC0LD_1RE1LB_0RF1RF_1RA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE1LF_0RC1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE1RF_0LC1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE1LF_1LB1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE1RF_1RB1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_09 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RC1LD_0LE1LF_1RD1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LC1RD_0RE1RF_1LD1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE1LD_0LE1LF_1RC1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE1RD_0RE1RF_1LC1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12410_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE1LD_0LE1LF_1RE1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE1RD_0RE1RF_1LE1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12410_13 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE1RB_0RA0LB_1RF0RE_1RD0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_12410_14 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_0LE---_1LF0RD_1LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LF0RD_0RE---_1RF0LD_1RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.
