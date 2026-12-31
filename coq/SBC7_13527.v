(* SBC7_13527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13527_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA---_1RB1RF_0LB1LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA---_1LB1LF_0RB1RG_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13527_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA0LG_1RB1RF_0LB1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA0RG_1LB1LF_0RB1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13527_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1LF_1RC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13527_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1RC_1RF1LB_1LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13527_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE1LF_1RD0RA_1LG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE1RF_1LD0LA_1RG1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13527_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1LD_0LB0LA_0RF---_0RG1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1RD_0RB0RA_0LF---_0LG1LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13527_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1LD_0LB0LA_0RF---_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1RD_0RB0RA_0LF---_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LB_0LB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LB_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LB_1LD1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13527_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LE_0LB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13527_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LD_0RE0RA_0RF0LE_0LB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13527_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA0LG_1RF1LD_1LA0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
