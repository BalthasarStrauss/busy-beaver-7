(* SBC7_12863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE1LD_0LC0RA_1LA0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12863_01 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE0LD_1LE0RC_1LF---_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE0RD_1RE0LC_1RF---_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1LG0RD_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_03 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD0RB_1LE0RG_1RC0LF_0RD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_04 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LA1RD_0LE0RF_1RC1RF_0RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_05 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LA1RD_1LE0RF_0LA1RF_0RB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12863_06 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0RA_1LD1LE_0LF1LC_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD0LA_1RD1RE_0RF1RC_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12863_07 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RA_1RE0LF_0RF1RF_1LG1LB_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LA_1LE0RF_0LF1LF_1RG1RB_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12863_08 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_0LE0RA_1RG0LF_0RC1LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_09 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RF_1LE0RB_0RA1RF_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_10 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE---_0RA1RB_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_11 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_12 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RG_0RA1RF_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_13 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RB_0RA0RB_0RD0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12863_14 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RB_0RA0RB_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
