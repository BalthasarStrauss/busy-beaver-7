(* SBC7_15516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15516_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15516_01 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15516_02 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15516_03 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_04 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD0RF_0RE0LF_1LF0LB_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD0LF_0LE0RF_1RF0RB_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_05 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD0RF_0RE0LG_1LF0LB_0LA1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD0LF_0LE0RG_1RF0RB_0RA1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_15516_06 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD0RG_1LB0LE_0LF1LD_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD0LG_1RB0RE_0RF1RD_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_07 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD0LD_1LE1RF_0LF---_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_08 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD0RG_0LE1RA_1LF0RB_1LA1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_09 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD0RG_0LE1RA_1LF0RC_1LA0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15516_10 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD0RG_0LE1RA_1LF0RC_1LA0RE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD1RG_0LE1RA_1LF0RC_1LA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_12 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0RD_0LA0LE_0RF---_1RG0LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0LD_0RA0RE_0LF---_1LG0RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15516_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0RD_0LA0RE_0LF1LE_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0LD_0RA0LE_0RF1RE_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15516_14 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0RD_0LA1RE_0LB0LF_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0LD_0RA1LE_0RB0RF_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
