(* SBC7_15414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15414_00 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LF0RD_0RE0LG_1LB1RA_0RE0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15414_01 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RF0RD_0RE0LF_1LB1RA_0LG---_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15414_02 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_0LB1LD_0RF---_1LC1RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15414_03 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LF0RD_0RE1RB_1LC1LA_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LE_0RF0LD_0LE1LB_1RC1RA_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15414_04 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LF1RD_1LB1LE_1LG0RC_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LE_0RF1LD_1RB1RE_1RG0LC_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15414_05 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LF0RD_1LA0RF_0RC---_0LD1RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LE_1RF0LD_1RA0LF_0LC---_0RD1LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15414_06 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RG0LD_0LE---_1RF1LB_0RB1LA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LF_0LG0RD_0RE---_1LF1RB_0LB1RA_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15414_07 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LE1RD_0RC0LF_0LA1LD_0LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LF_1RE1LD_0LC0RF_0RA1RD_0RE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15414_08 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RA1RD_1LA1LE_0LD0RB_0RE0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15414_09 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE1LF_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15414_10 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LA1RD_0RE1LD_1LC1RF_1RB0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15414_11 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE0RD_0RB0LA_1LF---_1RG0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE0LD_0LB0RA_1RF---_1LG0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15414_12 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE1RD_0RC0LF_0LA1LD_0LE0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE1LD_0LC0RF_0RA1RD_0RE0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15414_13 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LF0RD_0RE0LE_1LB1RA_0RE0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15414_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LG_0RE0LF_1LF---_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0RG_0LE0RF_1RF---_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
