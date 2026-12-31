(* SBC7_12408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12408_00 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12408_01 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_12408_02 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD1LB_0LE0RF_1RA0LG_---1RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD1RB_0RE0LF_1LA0RG_---1LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LE1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RE1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LE1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RE1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LE1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RE1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LF1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RF1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RA1LD_0LE0LF_0LF1LB_1RC---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LA1RD_0RE0RF_0RF1RB_1LC---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RA1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LA1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_09 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RB1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LB1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RB1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LB1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RB1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LB1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RC1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LC1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_13 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RC1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LC1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12408_14 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RC1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LC1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
