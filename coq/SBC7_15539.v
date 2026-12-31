(* SBC7_15539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15539_00 : ~halts (TM_from_str "1RB1LC_0RC1LB_1LD0RE_0RD1LE_0LA1RF_0LB1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_1RD0LE_0LD1RE_0RA1LF_0RB1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_15539_01 : ~halts (TM_from_str "1RB1LC_0RC1LB_1LD0RF_1LE---_0LA0LD_0RG1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_1RD0LF_1RE---_0RA0RD_0LG1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_15539_02 : ~halts (TM_from_str "1RB1LC_0RC1LB_1LD0RF_1LE---_0LA0LD_1RG1RB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_1RD0LF_1RE---_0RA0RD_1LG1LB_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15539_03 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD0LA_1RE1RG_---1RF_1LC0RB_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_04 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD0RE_0LA1RG_0LF1RB_1LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RC_1RD0LE_0RA1LG_0RF1LB_1RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15539_05 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD1RG_0LE0RC_1LA0LF_0LG---_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RC_1RD1LG_0RE0LC_1RA0RF_0RG---_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15539_06 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1RD_1RF1RG_1LC0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_07 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0RF_0RE0LF_1LF0RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD0LF_0LE0RF_1RF0LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_08 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0RF_0RE0LF_1LF1RB_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD0LF_0LE0RF_1RF1LB_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_09 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD1LG_0RE0LF_1LF0RF_0LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD1RG_0LE0RF_1RF0LF_0RA0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_10 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD1LG_0RE0LF_1LF0RF_0LA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD1RG_0LE0RF_1RF0LF_0RA1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15539_11 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD1LG_0RE0LF_1LF0RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD1RG_0LE0RF_1RF0LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15539_12 : ~halts (TM_from_str "1RB1LC_0RC1LD_0RD1RE_1LE0LF_0RA0LB_0LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_0LD1LE_1RE0RF_0LA0RB_0RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15539_13 : ~halts (TM_from_str "1RB1LC_0RC1LD_1RD0RG_0LA1LE_1RC1LF_0RB0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RD_1LD0LG_0RA1RE_1LC1RF_0LB0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15539_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0LF_1LA0LD_0LF0RE_1LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0RF_1RA0RD_0RF0LE_1RG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
