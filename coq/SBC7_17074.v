(* SBC7_17074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1LD_1LE1LD_0LB1LG_0RB---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1RD_1RE1RD_0RB1RG_0LB---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1LD_1LE1LD_0LB1LG_1RB---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1RD_1RE1RD_0RB1RG_1LB---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1LD_1LE1LD_0LB1LG_1RB---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1RD_1RE1RD_0RB1RG_1LB---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1RD_1LE1LD_0LB1LG_0RB---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1LD_1RE1RD_0RB1RG_0LB---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1RD_1LE1LD_0LB1LG_1RB---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1LD_1RE1RD_0RB1RG_1LB---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17074_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1RD_1LE1LD_0LB1LG_1RB---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1LD_1RE1RD_0RB1RG_1LB---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_0RG1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_0RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_0RG1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_1RG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_1RG1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17074_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1RD_0RE1LD_0LC0LB_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17074_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LA_0RA0LE_0RF0LG_0LA0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD1RA_0LA0RE_0LF0RG_0RA0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17074_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1RD_0RB0LC_0LE1LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1LD_0LB0RC_0RE1RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17074_14 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1RD_0RB0LC_0LF---_1LB1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1LD_0LB0RC_0RF---_1RB1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
