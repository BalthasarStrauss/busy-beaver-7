(* SBC7_13015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13015_00 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF1RE_1LB0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF1LE_1RB0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13015_01 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_---0LE_0RG1LF_1RB1RD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13015_02 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_0LG0LE_0RF0LB_0LA0RB_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13015_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_1RB0LE_0RF0LB_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13015_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0RF0LE_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13015_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_0LE0RB_0RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13015_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0RC0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13015_07 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_1LE0LA_0RD0LF_1RG0LB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13015_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0LB1LF_0LB0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0RB1RF_0RB0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13015_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0RD1LF_0LB0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0LD1RF_0RB0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13015_10 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LG1LD_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RG1RD_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13015_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1LA_0RE0LF_1LF0RF_0LG0RF_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13015_12 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0RF0LA_1RB1LC_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0LF0RA_1LB1RC_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13015_13 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RE_0LF0LA_1RC0LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LE_0RF0RA_1LC0RB_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13015_14 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LG0LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RG0RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
