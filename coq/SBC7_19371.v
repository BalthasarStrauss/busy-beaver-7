(* SBC7_19371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19371_00 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0LE_0LE1RB_0RG1LA_---0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0RE_0RE1LB_0LG1RA_---0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19371_01 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1LE_0LA1RF_0LD1RG_0RG---_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19371_02 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1RE_1LA1RG_0RG0LB_0LE---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19371_03 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1RE_1LC1RG_0RG0LB_0LE---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_19371_04 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LA1LF_0LB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_19371_05 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0LB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_19371_06 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LF0RD_0LB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19371_07 : ~halts (TM_from_str "1RB1LB_0RC1RC_0RD0LE_1RE0RG_0LF1RB_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19371_08 : ~halts (TM_from_str "1RB1LB_0RC1RC_0RD0LE_1RE0RG_0LF1RB_1LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19371_09 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LA0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19371_10 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_1RE0RA_1LF0RC_---0LG_1LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19371_11 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LD0LC_1LA1LF_---0RA_0RG1LG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LE_1RD0RC_1RA1RF_---0LA_0LG1RG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19371_12 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD0LE_1RE0RG_1LA0RC_0LE0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19371_13 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD1LE_1RC1LE_1RA0LF_0LE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD1RE_1LC1RE_1LA0RF_0RE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19371_14 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD1LE_1RD1LE_1RA0LF_0LE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD1RE_1LD1RE_1LA0RF_0RE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.
