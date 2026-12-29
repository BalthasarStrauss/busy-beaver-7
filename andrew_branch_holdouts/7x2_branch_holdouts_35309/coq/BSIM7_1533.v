(* BSIM7_1533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=446391598031 ops=2783618 p=10 *)
Lemma bsim_1533_00 : halts (TM_from_str "1RB1RG_0RC0LD_1LD1RC_1LE0RF_---1LF_1RA0LF_0RD1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 2783634). vm_cast_no_check (eq_refl (Some true)). Qed.
