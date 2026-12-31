(* SBC7_14618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_00 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_14618_01 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LG1RD_1LE1RA_1RD0LF_1LD0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_1RG1LD_1RE1LA_1LD0RF_1RD0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14618_02 : ~halts (TM_from_str "1RB0RC_0LC0RB_0LE1RD_0RE---_1LF1RA_0LA1LG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14618_03 : ~halts (TM_from_str "1RB0RC_0LC0RB_0LE1RD_0RE---_1LF1RA_0LA1LG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14618_04 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LD1RD_1LE0RA_1LF1LB_1LG1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_0RD1LD_1RE0LA_1RF1RB_1RG1LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14618_05 : ~halts (TM_from_str "1RB0RC_0LC0RD_0LD1LC_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LD_0RD1RC_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_06 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_07 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_08 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_09 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14618_10 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14618_11 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RB1RD_0RE1RF_1LF1RC_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14618_12 : ~halts (TM_from_str "1RB0RC_0LC0RE_---1LD_0LE0LE_1LF1RG_1LA0LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_---1RD_0RE0RE_1RF1LG_1RA0RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14618_13 : ~halts (TM_from_str "1RB0RC_0LC0RE_---1LD_0LE0RA_1LF1RG_1LA0LF_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_---1RD_0RE0LA_1RF1LG_1RA0RF_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14618_14 : ~halts (TM_from_str "1RB0RC_0LC0RE_---1LD_0LE1RF_1LF1RG_1LA0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_---1RD_0RE1LF_1RF1LG_1RA0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
