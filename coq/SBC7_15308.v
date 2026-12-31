(* SBC7_15308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15308_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF1LD_0RE0RA_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15308_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF1LD_0RE0RA_0RF0LB_0LB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15308_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF1LD_0RE0RA_0RF0LB_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15308_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF1LD_0RE0RA_0RF0LB_1LD1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15308_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF1LD_0RE0RA_0RF0LE_0LB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15308_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0RA_1LF1LG_0RA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0LA_1RF1RG_0LA1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15308_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE---_0RA0LF_1LG0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE---_0LA0RF_1RG0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15308_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE---_1RB0LF_1LG0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE---_1LB0RF_1RG0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_15308_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE0LD_0LF0LC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE0RD_0RF0RC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15308_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE0RG_0RA0LF_1LD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE0LG_0LA0RF_1RD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15308_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE0RG_0RA0LF_1LD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE0LG_0LA0RF_1RD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15308_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE0RG_1RB0LF_1LD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE0LG_1LB0RF_1RD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15308_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE1LD_0LF0LC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE1RD_0RF0RC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15308_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LC_1LE1RG_1RB0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RC_1RE1LG_1LB0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15308_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LD_0LE0LG_1LF0LD_0RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RD_0RE0RG_1RF0RD_0LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F F E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
