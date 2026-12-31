(* SBC7_15369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_15369_00 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LG0RE_0LF0RF_0LC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RG0LE_0RF0LF_0RC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15369_01 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LG1LE_---0LF_1LG0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RG1RE_---0RF_1RG0RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15369_02 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RE_0RB0LA_1RF---_1RA0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15369_03 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RC_0LE0RF_---1RF_1LB1RG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15369_04 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LG_1LG0LE_0LD0LF_0RE---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RG_1RG0RE_0RD0RF_0LE---_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15369_05 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1LG_0RA0LE_1LC1LF_1LA---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1RG_0LA0RE_1RC1RF_1RA---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [0;0] [1] [0;0;1;1] [0;1;1;1] [0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15369_06 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LA0RA_0RG1LE_1LF---_0LB0LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0RA0LA_0LG1RE_1RF---_0RB0RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15369_07 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LB---_1LE1RA_1LF0LE_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0RB---_1RE1LA_1RF0RE_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15369_08 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LD0RF_1LF1LE_1RG0LF_0LB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0RD0LF_1RF1RE_1LG0RF_0RB0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15369_09 : ~halts (TM_from_str "1RB1LB_1RC0RD_0RD0RB_0LE0LG_1LF0LC_0RA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15369_10 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LA0LE_0RE1LE_0LB1LF_1RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RA0RE_0LE1RE_0RB1RF_1LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15369_11 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LA0RF_1LG1RE_0RC0LF_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_15369_12 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LC0LD_1LB1LE_1RF0LF_0LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RC0RD_1RB1RE_1LF0RF_0RA0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [0;1] [1] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15369_13 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LC_0LF1LE_0LG0LC_1RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RC_0RF1RE_0RG0RC_1LE---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15369_14 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LC_1RB1LE_0LG0LF_1LD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RC_1LB1RE_0RG0RF_1RD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
