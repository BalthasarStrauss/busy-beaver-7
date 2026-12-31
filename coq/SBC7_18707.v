(* SBC7_18707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18707_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RB_1RE1LC_1LA0RF_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18707_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RB_1RE1RA_1RF0RG_1LA1LF_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18707_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RB_1RE1RA_1RF0RG_1LA1LF_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18707_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LD_1RE1RG_0RB1RE_0LE0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18707_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1LC_1RE0LB_0RF1LE_---1RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0RD1RC_1LE0RB_0LF1RE_---1LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18707_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1LC_1RE0LB_0RF1LF_---1RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0RD1RC_1LE0RB_0LF1RF_---1LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18707_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1RC_1RG0LE_0LG1RF_1LA---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18707_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF0LD_1RE0LB_0RB0RE_1LA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18707_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1RD_1RE0LB_0RB0RE_1LA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18707_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LG0LD_1RA1LE_0RA0LB_1LC1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18707_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LG0LD_1RA1LE_0RA1LG_1LC1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18707_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA0LD_1RA1LE_0RE0LB_0RG1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18707_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA0LD_1RA1LE_0RE0LB_0RG1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18707_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA0LD_1RA1LE_0RE0LB_1LG1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18707_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LA_1RG1RE_0RB---_1LA1RC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
