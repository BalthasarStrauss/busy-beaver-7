(* SBC7_16455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16455_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LC_0LE0LB_1LA1RG_1LC0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RC_0RE0RB_1RA1LG_1RC0LE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16455_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1LG_1LE1RF_0LA0LC_0RB0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16455_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1LG_1RE0LC_1LA1RB_0LB---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=111101 d1=111100 d1a=- *)
Lemma sbc7_16455_03 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RG_1RE1LA_1LD0RB_0LE1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD1LG_1LE1RA_1RD0LB_0RE1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D F [1] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;0;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB0RD_1LE0RC_0LA0LE_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB0LD_1RE0LC_0RA0RE_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16455_05 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LC1LD_1LG1RE_0LA0RD_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RC1RD_1RG1LE_0RA0LD_0LG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_0LG1LD_0LB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_0RG1RD_0RB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16455_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16455_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
