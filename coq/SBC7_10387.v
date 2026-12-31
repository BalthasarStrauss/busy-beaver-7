(* SBC7_10387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10387_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0RD_0RF1LC_1LA0RC_0LC1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0LD_0LF1RC_1RA0LC_0RC1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10387_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0RD_1LA1LB_0LF1RA_1RA0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0LD_1RA1RB_0RF1LA_1LA0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10387_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0RD_1LE0RB_1LA0LB_1RD1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_10387_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_0LC1LA_1RC1RB_1LE0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_0RC1RA_1LC1LB_1RE0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_0RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LF1LD_1LE---_0LB0LB_1RB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RF1RD_1RE---_0RB0RB_1LB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_10387_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LF1LD_1LE1LA_0LB0LB_0RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RF1RD_1RE1RA_0RB0RB_0LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LG1LD_1LE---_1RB0LB_1RB0RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RG1RD_1RE---_1LB0RB_1LB0LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LG1LD_1LE---_1RB0LB_1RB0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RG1RD_1RE---_1LB0RB_1LB0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10387_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LG1LD_1LE---_1RB0LB_1RB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RG1RD_1RE---_1LB0RB_1LB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10387_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RB0LD_1LE1LB_1LA1LB_1RB1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1LB0RD_1RE1RB_1RA1RB_1LB1LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
