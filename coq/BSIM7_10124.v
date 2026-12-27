(* BSIM7_10124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528685356618 ops=30254031 p=12 *)
Lemma bsim_10124_00 : halts (TM_from_str "1RB0LA_0LC1RD_0LB1LA_1RE---_0RF0RD_1RG0LD_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254047). vm_cast_no_check (eq_refl (Some true)). Qed.
