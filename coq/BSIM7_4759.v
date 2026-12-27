(* BSIM7_4759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19069770008577 ops=21819071 p=12 *)
Lemma bsim_4759_00 : halts (TM_from_str "1RB1RD_1LC1RB_0LF1LD_1LE0RA_0RF0LC_---1LG_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21819087). vm_cast_no_check (eq_refl (Some true)). Qed.
