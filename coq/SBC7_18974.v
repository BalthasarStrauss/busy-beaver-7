(* SBC7_18974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18974_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LE0RA_0RB0RG_1RD0LD_1RD1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_0RE---_0RB0LA_1RE0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_0RE---_0RB0LA_1RE0LG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_0RE---_0RB0RD_1RG0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18974_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_0RE---_0RB0LA_1RE0LG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18974_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_0RE---_0RB0RD_1RG0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB1LE_---0RA_1RD0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RB1LE_---0RA_1RD0LG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_0RE0LA_0RB0RG_1RE0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18974_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RD0LD_0RB1LE_0LF0RA_1RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18974_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_1RE0LB_0RG0RB_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0RC_1LE0RB_0LG0LB_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18974_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_1RE0LB_1RG0RB_0LA1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0RC_1LE0RB_1LG0LB_0RA1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18974_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_0LF0LE_1LD1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18974_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LD_1LE0RG_0LC1LD_1RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18974_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LA1RE_1RB1RG_1LC0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
