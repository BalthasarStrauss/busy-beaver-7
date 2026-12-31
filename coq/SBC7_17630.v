(* SBC7_17630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17630_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RB_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LB_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17630_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RB0RB_1LG0LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LB0LB_1RG0RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17630_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RB0RB_1LG0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LB0LB_1RG0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17630_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_1LE0LE_1RB1LF_1LG0LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_1RE0RE_1LB1RF_1RG0RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17630_04 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LG_1LE0RB_1LA0LF_1LD0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RG_1RE0LB_1RA0RF_1RD0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17630_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_0RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_0LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17630_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RD_1RB0LF_1LF1RE_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LD_1LB0RF_1RF1LE_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17630_07 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LB1LF_0RA1LD_0LE0LA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LG_1RB1RF_0LA1RD_0RE0RA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17630_08 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LF_1LE1RB_1LC0LE_0LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RF_1RE1LB_1RC0RE_0RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17630_09 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LE_0LE1RB_0RA1LF_0LG0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RE_0RE1LB_0LA1RF_0RG0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17630_10 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RB_0LE0LG_0RA1LF_1LB0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LB_0RE0RG_0LA1RF_1RB0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17630_11 : ~halts (TM_from_str "1RB---_1LB0RC_1LD1RD_0LE0LG_1LF0RC_1RD0LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RD1LD_0RE0RG_1RF0LC_1LD0RD_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17630_12 : ~halts (TM_from_str "1RB---_1LB0RC_1LE1RD_1RC0RA_0LG0RF_1RD0LE_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RE1LD_1LC0LA_0RG0LF_1LD0RE_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17630_13 : ~halts (TM_from_str "1RB---_1LB0RC_1RA1LD_0LE0LF_0LF0LG_0RC0LE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LA1RD_0RE0RF_0RF0RG_0LC0RE_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17630_14 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LD_0LE0RC_0LF1LG_1LC0LE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RD_0RE0LC_0RF1RG_1RC0RE_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
