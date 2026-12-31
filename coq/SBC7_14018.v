(* SBC7_14018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14018_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE1RD_1LA1RC_1LF0RA_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE1LD_1RA1LC_1RF0LA_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_14018_01 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD0RD_1RF0LE_0RC1LG_1LA0RF_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D F [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14018_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RE1LD_0RA---_0LF0RD_0RG0RF_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14018_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1RD_0RF1LA_1LD1LG_1LF1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_---1LD_0LF1RA_1RD1RG_1RF1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14018_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LC0LD_0LE1RG_1RF0LF_0RA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14018_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0LD_1LB1LD_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0RE0RD_1RB1RD_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14018_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0LD_1LB1LD_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0RE0RD_1RB1RD_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14018_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0RD_1RF0LB_1LA0LG_0RB0RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14018_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA0LD_1RE0LF_1RB1RG_1LD1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0LG_0LA0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0RG_0RA0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_0LG0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_0RG0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_0LG0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_0RG0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_0LG0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_0RG0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14018_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_0LG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_0RG0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
