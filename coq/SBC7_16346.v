(* SBC7_16346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16346_00 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD1RC_1LE0RA_0LG0LA_0RF0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16346_01 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE0RD_1RE---_1LA1RG_1RA0LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16346_02 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16346_03 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1LD_0LE1RA_0RF0LB_1LB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE1RD_0RE1LA_0LF0RB_1RB1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16346_04 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1RD_0LB---_1LA1RG_1RA0LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_16346_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LA_0RE0LB_1RF0RC_1LA1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16346_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LA_1RE0LA_1RA0RG_0RD1RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16346_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LD_0RE1LB_1LF0RF_0LG1LA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_---1RD_0LE1RB_1RF0LF_0RG1RA_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16346_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16346_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16346_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LD1LC_1RE1RG_0RA---_1RD0LA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16346_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16346_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE0RD_1RE---_1LA0RG_0RG0LA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16346_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE0RD_1RE---_1LA0RG_0RG1RE_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16346_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE0RD_1RE---_1LA0RG_0RG1RE_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
