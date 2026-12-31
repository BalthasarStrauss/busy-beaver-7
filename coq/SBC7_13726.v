(* SBC7_13726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13726_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF1LD_0LE1LC_1RC0LE_1RB1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF1RD_0RE1RC_1LC0RE_1LB1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_1LE---_0LF0LG_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_1RE---_0RF0RG_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_1LE---_0LF0LG_0LB0RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_1RE---_0RF0RG_0RB0LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_1LE---_0LF1LB_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_1RE---_0RF1RB_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_1LE---_0LF1LB_0LB0RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_1RE---_0RF1RB_0RB0LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_1LE---_0LF1RG_0LB1RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_1RE---_0RF1LG_0RB1LF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13726_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD1LC_0RE0RA_1LF1RF_0LC---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13726_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD1LC_0RE0RA_1LF1RF_0LC---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13726_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RE0LD_0LB1RB_---1RF_1RA0RC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LG_0LB1RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RG_0RB1LF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13726_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF1LB_0LB0RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF1RB_0RB0LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13726_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE1LF_0LB1RG_---0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE1RF_0RB1LG_---0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13726_12 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1RD_0RE0LC_0LC1RA_1LF0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13726_13 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LD0LC_0RE0LB_1LF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RD0RC_0LE0RB_1RF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13726_14 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LF1RD_0RG0LE_0LB0RB_0RD---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RF1LD_0LG0RE_0RB0LB_0LD---_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
