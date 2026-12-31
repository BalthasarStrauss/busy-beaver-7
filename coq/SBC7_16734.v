(* SBC7_16734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16734_00 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD1RE_1LA0LF_1RG1LD_1RF0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16734_01 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LB_0LE---_1RG0LF_1LE0RD_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16734_02 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LB_0RE---_1RF0LG_0LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16734_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LB_0RE---_1RF0LG_1LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16734_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16734_05 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LD_1LE1RG_0LF1LE_1RF1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_06 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD1RF_1RE0LD_1LE0LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_07 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LD0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_08 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA1RE_0RC0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_16734_09 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD0RA_0LE1RC_0LG0LF_0LB1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A C [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_16734_10 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD0RA_0LE1RC_1LG0LF_0LB1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A C [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_11 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD1RF_0LA0RE_---0LC_0RG1RD_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16734_12 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD1LF_1LE1RG_1LA0LE_---0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LD_0RD1RF_1RE1LG_1RA0RE_---0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_13 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA---_0RG1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16734_14 : ~halts (TM_from_str "1RB1RC_0RC0RD_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
