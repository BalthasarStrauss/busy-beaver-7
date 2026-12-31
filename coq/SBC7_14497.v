(* SBC7_14497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14497_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RE_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LE_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LG_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RG_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_0RB0LF_1RA1LD_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0RE1RD_0LB0RF_1LA1RD_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RE0LD_1LE1RG_1RA0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_1LE0RD_1RE1LG_1LA0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RE0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_1LE0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14497_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RE1LD_0RB0LG_1RB1LF_---0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_1LE1RD_0LB0RG_1LB1RF_---0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_14497_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RF1RD_1LE0LD_0LB1LG_0LA0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14497_08 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE1RF_1RA0LD_0LE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14497_09 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_0RE0LG_0LB---_1RD1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14497_10 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_0RE0LG_0LB---_1RD1RA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14497_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RG1LD_1RE1RB_0RA0LF_---0LD_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14497_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1LE0LB_1RA1LF_0LG1LG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14497_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14497_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA1RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
