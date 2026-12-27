(* BSIM7_10636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131396147230029 ops=32291935 p=12 *)
Lemma bsim_10636_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD1RG_1LE1LD_1RF0LD_---0LB_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32291951). vm_cast_no_check (eq_refl (Some true)). Qed.
