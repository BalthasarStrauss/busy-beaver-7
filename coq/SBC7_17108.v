(* SBC7_17108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17108_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD0LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17108_01 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_17108_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_0LE0LE_0LF0RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD---_0RE0RE_0RF0LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_17108_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_0LE0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD---_0RE0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17108_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_1LE1LD_1RF0LD_1RA0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_17108_05 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_1RD0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD---_1LD0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17108_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RA_1RB0LA_0LF---_0RG1LF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17108_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RD_1LA0LE_0LF0LF_1LA0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17108_08 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RE_0LA1LD_0RF0RB_1LD0LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17108_09 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD0RG_1LE1RA_0LB0LF_0RA1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_17108_10 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD1RG_1LE1RA_0LB0LF_0RA1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17108_11 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD1RG_1LB0RB_1RB0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17108_12 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_1LG0RA_1LB0RF_0LB1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_1RG0LA_1RB0LF_0RB1RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17108_13 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_1LE1RF_1RG0LD_0LB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17108_14 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RF_1LE---_1LG0LB_1RA0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
