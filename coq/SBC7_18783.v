(* SBC7_18783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18783_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RA1LE_0RE0LF_1LC---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18783_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RA1LE_0RE0LF_1LC---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18783_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RA1LE_0RE0LF_1LC---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18783_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RE---_0LG0RF_0RB1RG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18783_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RE---_0RA0RF_0RB1RG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18783_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RE---_0RA0RF_0RB1RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18783_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB0LD_1RE1LF_1RB0RC_0RA---_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18783_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB1LA_1RF0RE_0LD---_1RB0RC_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18783_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RC1LD_0LE1RF_1RF1LB_0RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18783_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RC1LD_0LE1RF_1RF1LB_0RB1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18783_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF0LD_1RA1LE_0RE0LB_0RA0LF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18783_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF0LD_1RA1LE_0RE0LB_0RA1LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18783_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF0LD_1RA1LE_0RE0LB_0RA1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18783_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_0RE1LD_1RF0RA_0LC---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_0LE1RD_1LF0LA_0RC---_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18783_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RA1RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
