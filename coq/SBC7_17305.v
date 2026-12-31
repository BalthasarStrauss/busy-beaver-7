(* SBC7_17305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17305_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17305_01 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD0LC_1RE0RF_1LB0RA_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17305_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LF1RD_0RF0RE_0LF---_1LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17305_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LC0LF_0LE1RA_0RA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17305_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0RE1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE0LB_1RF1RA_0LD0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE0RB_1LF1LA_0RD0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE0LB_1RF1RA_0LD0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE0RB_1LF1LA_0RD0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE0LB_1RF1RA_0LF0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE0RB_1LF1LA_0RF0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE0LB_1RF1RA_0LF0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE0RB_1LF1LA_0RF0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE0LB_1RF1RA_0RC0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE0RB_1LF1LA_0LC0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17305_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE1RF_1RF1RA_0LF0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE1LF_1LF1LA_0RF0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17305_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0LD_1RA0LB_1LF0RF_0RB0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17305_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE1LA_1RF1LE_1RE0RB_1RA---_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_17305_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LG0LD_0LE0RA_1LF---_0RA1LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RG0RD_0RE0LA_1RF---_0LA1RB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17305_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
