(* SBC7_15897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15897_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_1LA0LG_1LF1LB_0LA1LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_1RA0RG_1RF1RB_0RA1RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15897_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_1LA0LG_1RF1LB_0LA1LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_1RA0RG_1LF1RB_0RA1RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15897_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_1RE0RE_0LG0LF_0RA1LF_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_1LE0LE_0RG0RF_0LA1RF_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_15897_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LE_1RF0LG_1RC0RB_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15897_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RD_0LD1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LD_0RD1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15897_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RD_0LD1LC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LD_0RD1RC_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15897_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RD_0LG1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LD_0RG1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15897_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RD_1LG1LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LD_1RG1RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15897_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RF_0LD1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LF_0RD1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15897_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0LG_0RF1RF_0LD1LC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_0RA0RG_0LF1LF_0RD1RC_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15897_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LE1RA_0RG0RF_0LC0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15897_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_1RA1LB_0RG0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15897_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_1RA1RE_0RG0LF_1RB1LD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15897_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA---_0LA0RG_0RE0RD_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15897_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA---_0LA0RG_0RE1RD_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
