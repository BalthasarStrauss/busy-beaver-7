(* SBC7_10591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10591_00 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RD_0RB0LE_0LF1RE_---1LG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10591_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_0LA0LE_0LE1LD_0RB0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10591_02 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_0LA0LE_0LE1LD_0RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_03 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1LE0LE_0LF0LD_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1RE0RE_0RF0RD_1RA0LG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1LA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1RA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_05 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1LA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1RA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_06 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1LA1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1RA1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1LA1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1RA1RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10591_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA1RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10591_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10591_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LE_0LC---_0LB1LF_1LA0LE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10591_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LE_0LC---_1LB1LF_1LA0LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.
