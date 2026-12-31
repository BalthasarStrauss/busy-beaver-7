(* SBC7_12717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12717_00 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_0LE0RG_1RF1LC_0RA1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_0RE0LG_1LF1RC_0LA1LF_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12717_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RG_1LE0LG_1RD1LF_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LG_1RE0RG_1LD1RF_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12717_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0LG_1RA1LF_0LD0LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0RG_1LA1RF_0RD0RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12717_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE1LG_0RA1LF_1LB0LA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE1RG_0LA1RF_1RB0RA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12717_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE1LG_0RF1LF_1LB0LA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE1RG_0LF1RF_1RB0RA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12717_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RE_0LE---_0RF0LB_0LA1RG_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12717_06 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12717_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12717_08 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1LA_0LE0RB_0RF1LF_0LA0LG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12717_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12717_10 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1RB0RC_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12717_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1LE1RB_1LC0LE_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_12717_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LG_1RE1LG_1LF0RA_1LD0LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RG_1LE1RG_1RF0LA_1RD0RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_12717_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RF_1LE1LE_0LF1LB_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_12717_14 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE1LE_0LF1LB_1RA0LD_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
