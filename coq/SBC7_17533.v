(* SBC7_17533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17533_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RG_1LE0RA_0LA0RF_---1LD_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD1LG_1RE0LA_0RA0LF_---1RD_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17533_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0RA_1LE1LA_0LA0LG_1LD1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0LA_1RE1RA_0RA0RG_1RD1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17533_02 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0RD_1LF1LC_1LA0RC_1RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LE0LD_1RF1RC_1RA0LC_1LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17533_03 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_0RG1RE_1LE0LF_1LB1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_0LG1LE_1RE0RF_1RB1LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A B [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17533_04 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LF0RD_1LB1RE_1LA1RB_0LA1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RF0LD_1RB1LE_1RA1LB_0RA1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17533_05 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA0RG_0RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA0LG_0LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17533_06 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA0RG_0RD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA0LG_0LD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17533_07 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB1LE_1LC0RF_1RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB1RE_1RC0LF_1LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17533_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD1RC_1LA0RE_0LF0LA_1LE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD1LC_1RA0LE_0RF0RA_1RE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A E [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17533_09 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA0LE_1RB0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA0RE_1LB0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17533_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_0LE0LG_0RA0RF_1LB---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_0RE0RG_0LA0LF_1RB---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17533_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE0LF_1RB1LA_0RD1LG_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE0RF_1LB1RA_0LD1RG_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17533_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LG_0LF1LA_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1RD_1RA1RG_0RF1RA_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17533_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1LE1LG_1LA0RA_1RC1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_---1RD_1RE1RG_1RA0LA_1LC1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17533_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0LD_1LE1LG_1LA0LC_1RB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA0RD_1RE1RG_1RA0RC_1LB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
