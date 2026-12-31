(* SBC7_19974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19974_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1LE1RF_1LA0LB_1LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1LF0RD_1RE1LF_1RA0RB_1RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19974_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19974_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19974_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA0RF_1RD0LG_1RD1LE_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_1RA0LF_1LD0RG_1LD1RE_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19974_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RE0RB_1RF1RD_0RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19974_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RA_1RF1LE_0LE0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LA_1LF1RE_0RE0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19974_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LA_0RF1RE_1RB0LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RA_0LF1LE_1LB0RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19974_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LF_0RF1RE_1RB0LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RF_0LF1LE_1LB0RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19974_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LF_1RF1RB_1LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RF_1LF1LB_1RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
