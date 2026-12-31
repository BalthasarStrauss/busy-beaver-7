(* SBC7_12897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12897_00 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12897_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE0RA_0RA1LF_1LG0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE0LA_0LA1RF_1RG0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=0101 *)
Lemma sbc7_12897_02 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1RB_1LE0LA_0LF1LG_1LB1LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD1LB_1RE0RA_0RF1RG_1RB1RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12897_03 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_0RD1LE_0LF---_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12897_04 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1RE0RA_1LC1LB_1LE0RG_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12897_05 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1RE0RF_1LC1LB_0LG0RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12897_06 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1RE1RA_1LC1LB_0LG0RG_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12897_07 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LG_1LC1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12897_08 : ~halts (TM_from_str "1RB---_0RC1RG_1LB0LD_1LE1RB_0LG0LF_0RD0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12897_09 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RA_0LE1RG_1LB1LF_0LC0RD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12897_10 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE1RG_1RB0LF_0RC1LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12897_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RC_1LD0LE_0LF0RA_1LG0LC_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12897_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE1RB_1RC0LF_1LC1LE_0LE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12897_13 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LF_0LE0RG_1RA1LA_1RG0LD_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RF_0RE0LG_1LA1RA_1LG0RD_0LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12897_14 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LG_1RE0LA_1LB0RF_0RE1LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RG_1LE0RA_1RB0LF_0LE1RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
