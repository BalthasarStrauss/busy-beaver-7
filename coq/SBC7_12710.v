(* SBC7_12710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RA_1RB1LF_0LB1LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE0LA_1LB1RF_0RB1RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RE_1RB1LF_0LB1LA_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE0LE_1LB1RF_0RB1RA_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12710_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0LG_0RE0LG_1RF1RB_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12710_03 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0LG_0RE0LG_1RF1RD_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12710_04 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0LG_0RE1LB_1RF1RB_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_05 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RG_1RE1LA_1LE0LF_1RB1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LG_1LE1RA_1RE0RF_1LB1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LB_1LE1RD_1LF1RC_0RE0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RB_1RE1LD_1RF1LC_0LE0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12710_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RG_1LE1RB_0LF0LC_1LG0LA_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_08 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1LB0RE_1LF0LA_1LD0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1RB0LE_1RF0RA_1RD0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12710_09 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_0LB1RA_1RF0LD_1RE1LF_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_12710_10 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LB1LF_1RC---_0LD0LA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RB1RF_1LC---_0RD0RA_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_12710_11 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LB1LF_1RC1RB_0LD1LA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RB1RF_1LC1LB_0RD1RA_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF0RC_1LC0LA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF0LC_1RC0RA_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_13 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF0RC_1LC0LA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF0LC_1RC0RA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12710_14 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF1LG_1LC0LA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF1RG_1RC0RA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
