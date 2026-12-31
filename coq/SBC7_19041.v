(* SBC7_19041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19041_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF0RD_1RB1LE_0LB---_0LG0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RF0LD_1LB1RE_0RB---_0RG0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19041_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF1LD_1LE1LA_0LB0LD_0RB---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RF1RD_1RE1RA_0RB0RD_0LB---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19041_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF1LD_1LE1LA_0LB0LD_0RB---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RF1RD_1RE1RA_0RB0RD_0LB---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19041_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LG1LD_1LE---_0LF0LB_0RA0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RG1RD_1RE---_0RF0RB_0LA0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_19041_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LG1LD_1LE---_0LF0LB_1RE0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RG1RD_1RE---_0RF0RB_1LE0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19041_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RB0LD_0LE---_1LF1RB_1LA0LC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LB0RD_0RE---_1RF1LB_1RA0RC_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19041_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LD_0LE---_1LF1RB_1LA0LC_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RD_0RE---_1RF1LB_1RA0RC_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19041_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RE0LD_1LC0LD_0RB1RF_0LB1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19041_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RF1LD_1LE1RF_0LC0LD_0LG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LF1RD_1RE1LF_0RC0RD_0RG---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19041_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RF1RD_1RE0LD_1LF---_0LB0RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19041_10 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LC_1LE0LA_1LF1LF_0RG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RC_1RE0RA_1RF1RF_0LG---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19041_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LC_1LE0LA_1LF1RG_0RB---_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RC_1RE0RA_1RF1LG_0LB---_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19041_12 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LC_1LE0LA_1LF1RG_1RB---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RC_1RE0RA_1RF1LG_1LB---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19041_13 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LE1LD_1LA1LF_1RB1RE_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RE1RD_1RA1RF_1LB1LE_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19041_14 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RA1LD_1LA1LF_1RB1RE_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1LA1RD_1RA1RF_1LB1LE_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
