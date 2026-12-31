(* SBC7_20268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20268_00 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD1RE_1LA0LE_0RF0RF_1LC0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20268_01 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RG_0LA1LE_0RF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20268_02 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RG_0LA1LE_0RF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20268_03 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD---_1LE1RE_0RG0LF_1LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20268_04 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RG_1LE1RE_0RC0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20268_05 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RA1LD_1LE0RA_1LC0LC_1RD0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20268_06 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RD0LE_1LC0LA_1LD1LF_0RG---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0RC_1LD0RE_1RC0RA_1RD1RF_0LG---_1LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20268_07 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RG_0RD1RA_0LF0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20268_08 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RG_0RD1RG_0LF0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20268_09 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD1RE_1LE0RE_0RA0LB_1RG---_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20268_10 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD1RE_1LE0RE_0RA0LE_1RG---_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20268_11 : ~halts (TM_from_str "1RB1RF_0LB1LC_0RD0LB_1LE1LD_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20268_12 : ~halts (TM_from_str "1RB1RF_0LB1LC_0RD0LG_1LE1LD_1RA0RB_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20268_13 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LB_1RE0RB_1LC1RF_0RG0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20268_14 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LB_1RE0RB_1RB1RF_0RG0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
