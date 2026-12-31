(* SBC7_18680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18680_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RF_0RD0LA_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LF_0LD0RA_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18680_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RF_0RD0LA_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LF_0LD0RA_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18680_02 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RG---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LG---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_03 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_04 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_05 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18680_06 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18680_07 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LE1RD_0RB1LE_0LA0RD_0RE1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18680_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18680_09 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18680_10 : ~halts (TM_from_str "1RB0LF_0LC1RG_---0LD_0RE0RG_1RF0LF_1LA1RF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18680_11 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1RD_1RE0RG_1LE0LA_1LA1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_12 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA1RD_0RE0RA_1LC1RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA1RD_0RE0RA_1LC1RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18680_14 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_0LC0RA_0RF0RB_1LB1RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
