(* SBC7_17925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17925_00 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_1LA1LF_1LB0LG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_1RA1RF_1RB0RG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17925_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB0RF_0RD1LG_0LC0LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB0LF_0LD1RG_0RC0RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17925_02 : ~halts (TM_from_str "1RB---_0LC0LF_1RF1LD_1LE0RG_0LC1LA_0RD0LC_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LF1RD_1RE0LG_0RC1RA_0LD0RC_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17925_03 : ~halts (TM_from_str "1RB---_0LC0LG_0RG1LD_0LE0RF_0RF0LB_1LB0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LG1RD_0RE0LF_0LF0RB_1RB0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17925_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1LD_1LE0RB_0LC1LA_0RD1LG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF1RD_1RE0LB_0RC1RA_0LD1RG_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17925_05 : ~halts (TM_from_str "1RB---_0LC0RA_0LE0LD_1LC0LB_1LF0RG_1RE1LD_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0RE0RD_1RC0RB_1RF0LG_1LE1RD_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17925_06 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LD_1RE0LF_1LD0RB_1LG0RA_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LD0RD_1LE0RF_1RD0LB_1RG0LA_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17925_07 : ~halts (TM_from_str "1RB---_0LC0RB_0RE1RD_1LE0LG_1RB0LF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LE1LD_1RE0RG_1LB0RF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17925_08 : ~halts (TM_from_str "1RB---_0LC0RD_---1RD_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_---1LD_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17925_09 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_0RF1LA_1LG1LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_0LF1RA_1RG1RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17925_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RE0LD_0RC1RF_0LF0RA_1LG1RA_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17925_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1LD_0LB0RG_1RE1RF_0RA0RE_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17925_12 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0LE0LB_1LA0RE_1LC0RE_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_0RE0RB_1RA0LE_1RC0LE_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17925_13 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_1LE0RA_1RB0LG_1RG0LD_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RC_1RE0LA_1LB0RG_1LG0RD_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17925_14 : ~halts (TM_from_str "1RB---_0LC0RF_1LE1RD_1LD0LC_1RB0LF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RE1LD_1RD0RC_1LB0RF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
