(* SBC7_17975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17975_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1LF0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17975_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LC0RD_1LE0RG_1LF---_1LA0LE_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_0RC0LD_1RE0LG_1RF---_1RA0RE_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17975_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_0LD---_1LG0RE_0RF0LA_0LG1LA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_0RD---_1RG0LE_0LF0RA_0RG1RA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17975_03 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LE_1LC0RE_0RF1LG_0LC1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RE_1RC0LE_0LF1RG_0RC1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17975_04 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RF_1LA0LE_0LC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LF_1RA0RE_0RC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17975_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RG_1LA0LF_1LA---_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LG_1RA0RF_1RA---_0RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17975_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC1LD_1LF1RE_0LE0RA_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC1RD_1RF1LE_0RE0LA_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17975_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1LG_0LF1RE_0RC0LA_1RE1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1RG_0RF1LE_0LC0RA_1LE1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17975_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LE1RC_0LF0LD_0RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17975_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LB_1LE1LB_0LA1LE_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0RB_1RE1RB_0RA1RE_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17975_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LB_1LE1LB_0LA1LE_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0RB_1RE1RB_0RA1RE_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17975_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_1RG0LD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17975_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RG_0LB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17975_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0LA_1RF1LE_0LB0RG_0RE---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0RA_1LF1RE_0RB0LG_0LE---_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17975_14 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1LA_1LE0RF_0LB1LF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1RA_1RE0LF_0RB1RF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
