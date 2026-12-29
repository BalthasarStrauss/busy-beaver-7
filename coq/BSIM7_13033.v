(* BSIM7_13033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58390875075538 ops=29689803 p=12 *)
Lemma bsim_13033_00 : halts (TM_from_str "1RB1RD_1LC0LA_1RA1LB_0LD0RE_1RF0RC_---1RG_1RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29689819). vm_cast_no_check (eq_refl (Some true)). Qed.
