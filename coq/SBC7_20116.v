(* SBC7_20116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20116_00 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1RD_1LB0RE_1RC1RF_0LA0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=001011 d1a=- *)
Lemma sbc7_20116_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE---_0LB1LF_1RA0LE_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20116_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RB1LD_1LE1LA_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LB1RD_1RE1RA_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20116_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0LC_1LE1RF_0LB---_1RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20116_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0LC_1LE1RF_0LB---_1RA1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20116_05 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0LC_1LE1RF_0LB0RE_1RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20116_06 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0LC_1LE1RF_0LB1RF_1RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20116_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RG1LD_1LE0LF_0RA0LC_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LG1RD_1RE0RF_0LA0RC_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20116_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RG1LD_1LE1LF_0RA0LC_1RB---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LG1RD_1RE1RF_0LA0RC_1LB---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20116_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1RE0LF_0LF---_0LD1LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20116_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1RE0LF_0LF---_1LG1LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20116_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RF1LD_1LE0RG_0LC0LB_0RA0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LF1RD_1RE0LG_0RC0RB_0LA0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20116_12 : ~halts (TM_from_str "1RB1RC_1LC1LA_0LE0RD_1RC1LC_0LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RA_0RE0LD_1LC1RC_0RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20116_13 : ~halts (TM_from_str "1RB1RC_1LC1LA_1LE0LD_1RE0RG_0RF0LE_1LG1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RA_1RE0RD_1LE0LG_0LF0RE_1RG1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D E C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20116_14 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RF1LD_0LE1RD_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
