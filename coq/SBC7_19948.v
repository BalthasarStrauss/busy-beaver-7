(* SBC7_19948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19948_00 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19948_01 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RF_1LE---_0LA0RB_1LC0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LF_1RE---_0RA0LB_1RC0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19948_02 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RF_1LE---_0LA0RF_1LC0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LF_1RE---_0RA0LF_1RC0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19948_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_0LE0LC_1LF---_0LA1RB_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_0RE0RC_1RF---_0RA1LB_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19948_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_0LE0LE_1LF---_0LA1RB_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_0RE0RE_1RF---_0RA1LB_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19948_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RG_1LC0LE_1LF---_0LA1RB_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LG_1RC0RE_1RF---_0RA1LB_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19948_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1LC_1LE1RB_1LF---_1LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1RC_1RE1LB_1RF---_1RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19948_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RE_---0LE_0LA1RF_0RG0LD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LE_---0RE_0RA1LF_0LG0RD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19948_08 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RE_---0LE_0LA1RF_0RG1RG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LE_---0RE_0RA1LF_0LG1LG_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19948_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RG_0LB0RE_1LF---_0LA1RB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LG_0RB0LE_1RF---_0RA1LB_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19948_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1LC_0LA1RE_0RF---_1LD0RC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1RC_0RA1LE_0LF---_1RD0LC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19948_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1LG_0LA1RE_0RF---_1LD0RC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1RG_0RA1LE_0LF---_1RD0LC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19948_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1RD_0LA1RE_0RF---_1LD0RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1LD_0RA1LE_0LF---_1RD0LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19948_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RF_0LE---_0RE1LF_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LF_0RE---_0LE1RF_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19948_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RF_0LE---_0RE1LF_0LA1RB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LF_0RE---_0LE1RF_0RA1LB_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
