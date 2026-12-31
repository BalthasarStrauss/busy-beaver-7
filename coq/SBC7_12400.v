(* SBC7_12400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_12400_00 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LD_1LE1LG_0LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12400_01 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LD_1LE1LG_1RF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE0RF_1RD0LB_---1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE0LF_1LD0RB_---1LG_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RG---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LG---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LG_0LF0LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RG_0RF0RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LG_1LF0LB_0RA---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RG_1RF0RB_0LA---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LG_1LF0LB_1RD---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RG_1RF0RB_1LD---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LG_1RF0LB_---0RA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RG_1LF0RB_---0LA_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1LG_1RF0LB_---1RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1RG_1LF0RB_---1LD_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1RF_1RD0LB_---1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1LF_1LD0RB_---1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LE1LD_1LE---_0LF0LB_1LG1RF_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RE1RD_1RE---_0RF0RB_1RG1LF_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12400_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_1LC1LE_1LF---_1RG0LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RC_1RC1RE_1RF---_1LG0RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12400_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LC_1LC1LE_1LF---_1RG0LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RC_1RC1RE_1RF---_1LG0RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12400_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LD_1LE1LG_0LF0LB_1LB---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RD_1RE1RG_0RF0RB_1RB---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
