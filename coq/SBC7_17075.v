(* SBC7_17075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_00 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LF1LD_0RA---_0RB0LC_1RE1LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RF1RD_0LA---_0LB0RC_1LE1RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_01 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA---_0LB0LF_0RB0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA---_0RB0RF_0LB0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17075_02 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1RD_0RB0LA_0LE0LF_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1LD_0LB0RA_0RE0RF_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RD0LC_0LE0RA_0LF---_1RG0LG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17075_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RE0LD_0LB0LD_1RG1RF_1RC---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_05 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LD0RD_1LA0RE_1LA0LF_0LG1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_1RD0LD_1RA0LE_1RA0RF_0RG1RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17075_06 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LD1RB_0LA---_1RF1LG_1LE0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_1RD1LB_0RA---_1LF1RG_1RE0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_07 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LF1RD_0RF0LE_0RC0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_08 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LF1RD_0RF1LA_0RC0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17075_09 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LF1RD_0RF1RE_0RC0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17075_10 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RB---_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17075_11 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RB0RF_0LE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17075_12 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RB0RF_0LE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17075_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RB1RG_0RA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17075_14 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1LF_1RB---_1LG0RA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
