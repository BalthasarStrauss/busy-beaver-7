(* SBC7_12843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12843_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RA0LG_1RF1RA_0RB1RF_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12843_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0RC_1RE1LE_1LF0LA_0LG1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0LC_1LE1RE_1RF0RA_0RG1LG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12843_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LD_0RE1RB_0RF0LC_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12843_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RE1LC_0RC0LG_1RA1RD_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12843_04 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1RD_0LG1LE_0RF0LE_0LD0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12843_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1LD_1RB0LF_0LC1RF_1LG0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD1RD_1LB0RF_0RC1LF_1RG0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12843_06 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_0RE1RF_1LF1RC_0LC---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12843_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LC1RD_0RA1LE_1RG0LF_1LE0LC_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12843_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0RD_0RE0LD_1LC1RG_1RB1RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12843_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB0LD_0RF0LD_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12843_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LC_0LD1RE_0RF0LB_1RG1RA_1LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12843_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RF_0RG0LB_1RB1LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12843_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RF_0RG0LB_1RB1LA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12843_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RG_0RF0LE_0LB0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12843_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LB1RB_0RG1RF_1RA0RC_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.
