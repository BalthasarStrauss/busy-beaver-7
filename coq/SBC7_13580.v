(* SBC7_13580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010100 d1a=- *)
Lemma sbc7_13580_00 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RE_0LF0RC_1RF0RA_0LA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RB_1RD0LE_0RF0LC_1LF0LA_0RA0LG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;0] [0] [0;1;1;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13580_01 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1LG_1LA0RE_0RA0RF_1RD1RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13580_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1LA0RE_0RA0RF_1RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13580_03 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1LA0RE_0RA0RF_1RD1RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13580_04 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RF_1LE0LA_1RE1RF_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13580_05 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE0LF_0LB1RA_0RB---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE0RF_0RB1LA_0LB---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13580_06 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE0RF_0LB1RA_0LB1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE0LF_0RB1LA_0RB1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13580_07 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD1LG_1LE0RF_0LB0LC_0LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD1RG_1RE0LF_0RB0RC_0RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13580_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD1LG_1LE0RF_0LB1LF_0LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD1RG_1RE0LF_0RB1RF_0RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13580_09 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RE_1LG0RA_0RF---_1LG1RA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_13580_10 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RF_0RA1RE_1LA0LA_0RG---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13580_11 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RA_0LE0RF_1RF1LE_1RG0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13580_12 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RA_0LE0RG_1RB1LF_1RG1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13580_13 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RA_0LE0RG_1RF1LE_1RC0RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13580_14 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RG_0RE0RD_1LF1RA_0LC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
